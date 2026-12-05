module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_13290.WithoutMonotoneCond
public import Papers.arxiv_2206_13290.WithMonotoneCond
public import Papers.arxiv_2206_13290.Examples

/-!
# End-to-End Main-Theorem Instantiations and Live-Trajectory Counterexamples

Wires the concrete two-dimensional (`d = 2`), unit-batch (`b = 1`), nonconvex `C^1` (and non-`C^2`)
stochastic optimization model `(exampleAdam, exampleMeasure, exampleLoss)` from `Examples.lean` into
all eight main theorems and corollaries of Hideaki Iiduka, *"Theoretical analysis of Adam using
hyperparameters close to one without Lipschitz smoothness"* (`arXiv:2206.13290v1`), and witnesses
both Appendix A intermediate proof-step discrepancies directly on live `StochasticAdam` trajectories
satisfying all standing assumptions `(S1)`--`(S3)` and `(A1)`--`(A2)`.

## Main declarations

- **Section 3.1 instantiations (without Condition `\eqref{max_1}`)**:
  `example_thm_c1_cor_1` (Theorem 3.1 `\label{c1}` and Corollary 3.2 `\label{cor:1}` at
  `α = 10^{-3}`, `β₁ = 0.9`, `β₂ = 0.999`) and `example_thm_d1_cor_2` (Theorem 3.3 `\label{d1}`
  and Corollary 3.4 `\label{cor:2}` at `a = 2`, `b₁ = 1/2`, `b₂ = 1`).
- **Section 3.2 instantiations (with Condition `\eqref{max_1}`)**:
  `example_thm_c2` (Theorem 3.5 `\label{c2}`), `example_thm_c3` (Theorem 3.6 `\label{c3}`,
  `b₂ = 1`), `example_thm_d2` (Theorem 3.7 `\label{d2}`, `a = 1/2`), and `example_thm_d3`
  (Theorem 3.8 `\label{d3}`, `a = 1/4`, `b₂ = 1/2`).
- **Live-trajectory proof-step counterexamples**:
  `example_erratum_int_step` (Appendix A.7 `\label{int}`, lines 1848--1869) and
  `example_erratum_d1_step` (Appendix A.4 `\label{d1}`, lines 590 and 1718--1728).

## Source correspondence

- `arXiv:2206.13290v1`, Section 3 (`\ref{c1}`, `\ref{cor:1}`, `\ref{d1}`, `\ref{cor:2}`,
  `\ref{c2}`, `\ref{c3}`, `\ref{d2}`, `\ref{d3}`) and Appendix A (`\label{int}` lines 1850--1868,
  `\label{d1}` lines 1718--1728).

## Formalization Notes

- Witnesses both Appendix A intermediate proof-step discrepancies (`example_erratum_int_step` and
  `example_erratum_d1_step`) on live `StochasticAdam` trajectories; see
  `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Optimization Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2206_13290

private lemma norm_params_sub_le_two_mul {adam : StochasticAdam 2 1 ExampleOmega (ℝ × ℝ)}
    {C : ℝ} (hC : 0 ≤ C) (hcoord : ∀ j ω i, |(adam.params j ω).ofLp i| ≤ C)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) (ω : ExampleOmega) :
    ‖adam.params j ω - θ‖ ≤ 2 * C + ‖θ‖ := by
  have hsq : ∀ i : Fin 2, ((adam.params j ω).ofLp i) ^ 2 ≤ C ^ 2 := fun i ↦ by
    rw [← sq_abs]; nlinarith [hcoord j ω i, abs_nonneg ((adam.params j ω).ofLp i)]
  have hnorm_sq : ‖adam.params j ω‖ ^ 2 ≤ (2 * C) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hsq 0, hsq 1, sq_nonneg C]
  have hnorm : ‖adam.params j ω‖ ≤ 2 * C := by
    nlinarith [norm_nonneg (adam.params j ω), hC, hnorm_sq]
  linarith [norm_sub_le (adam.params j ω) θ]

private lemma diminishingLr_in_unit {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ diminishingLr a k ∧ diminishingLr a k ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [diminishingLr_succ]
    refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos m) ha)

private lemma diminishingLrZero_in_unit {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ diminishingLrZero a k ∧ diminishingLrZero a k ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    simpa only [diminishingLrZero_succ, ← diminishingLr_succ] using diminishingLr_in_unit ha (m + 1)

private lemma norm_params_sub_le_const_nine_tenths (lr beta2 : ℕ → ℝ)
    (hlr : ∀ k, 0 ≤ lr k ∧ lr k ≤ 1)
    (hv : ∀ k ω i, 4 ≤ ((exampleAdam lr (constLr (9 / 10)) beta2).secondMomentHat k ω).ofLp i)
    (θ : EuclideanSpace ℝ (Fin 2)) (j : ℕ) (ω : ExampleOmega) :
    ‖(exampleAdam lr (constLr (9 / 10)) beta2).params j ω - θ‖ ≤ 204 + ‖θ‖ := by
  have h := norm_params_sub_le_two_mul (C := 2 + 1 / (1 - (9 : ℝ) / 10) ^ 2) (by norm_num)
    (abs_params_le_of_const_beta1 lr beta2 (by norm_num) (by norm_num) hlr hv) θ j ω
  linarith

private lemma exampleAdam_measurable_uncurry (lr beta1 beta2 : ℕ → ℝ) :
    Measurable (Function.uncurry (exampleAdam lr beta1 beta2).gradOracle) := by
  simpa only [exampleAdam_gradOracle] using measurable_uncurry_exampleOracle

private lemma exampleAdam_measurable_sample (lr beta1 beta2 : ℕ → ℝ) (k : ℕ) (i : Fin 1) :
    Measurable ((exampleAdam lr beta1 beta2).sample k i) := by
  simpa only [exampleAdam_sample] using measurable_exampleSample k i

private lemma exampleAdam_iIndepFun (lr beta1 beta2 : ℕ → ℝ) :
    iIndepFun (fun p : ℕ × Fin 1 ↦ (exampleAdam lr beta1 beta2).sample p.1 p.2)
      exampleMeasure := by
  simpa only [exampleAdam_sample] using iIndepFun_exampleSample

private lemma exampleAdam_unbiased (lr beta1 beta2 : ℕ → ℝ)
    (θ' : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i : Fin 1) :
    Integrable (fun ω ↦ (exampleAdam lr beta1 beta2).gradOracle θ'
        ((exampleAdam lr beta1 beta2).sample k i ω)) exampleMeasure ∧
      ∫ ω, (exampleAdam lr beta1 beta2).gradOracle θ'
        ((exampleAdam lr beta1 beta2).sample k i ω) ∂exampleMeasure =
        gradient exampleLoss θ' := by
  simpa only [exampleAdam_gradOracle, exampleAdam_sample] using unbiased_exampleOracle θ' k i

private lemma exampleAdam_variance (lr beta1 beta2 : ℕ → ℝ)
    (θ' : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i : Fin 1) :
    Integrable (fun ω ↦ ‖(exampleAdam lr beta1 beta2).gradOracle θ'
        ((exampleAdam lr beta1 beta2).sample k i ω) - gradient exampleLoss θ'‖ ^ 2)
        exampleMeasure ∧
      ∫ ω, ‖(exampleAdam lr beta1 beta2).gradOracle θ'
        ((exampleAdam lr beta1 beta2).sample k i ω) - gradient exampleLoss θ'‖ ^ 2
        ∂exampleMeasure ≤ 3 ^ 2 := by
  simpa only [exampleAdam_gradOracle, exampleAdam_sample] using variance_exampleOracle θ' k i

/-- Concrete `d = 2` nonconvex stochastic instantiation of Theorem 3.1 and
Corollary 3.2 at Kingma--Ba default hyperparameters `α = 10^{-3}`, `β₁ = 0.9`,
`β₂ = 0.999` (`arXiv:2206.13290v1` line 511) around the stationary point `0`. -/
theorem example_thm_c1_cor_1 :
    let adam := exampleAdam (constLr (1 / 1000)) (constLr (9 / 10)) (constLr (999 / 1000))
    let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ 204 + ‖θ‖
    IsStationaryPoint exampleLoss 0 ∧ ¬ ConvexOn ℝ Set.univ exampleLoss ∧
      (∀ k : ℕ,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure ≤
          D 0 * adam.gradSqSup ^ ((1 : ℝ) / 4) /
              (adam.secondMomentInf ^ ((1 : ℝ) / 4) * (9 / 10)) *
            Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2) +
          (1 / 1000) * Real.sqrt (1 - (999 / 1000 : ℝ) ^ (k + 1)) /
              (2 * Real.sqrt adam.secondMomentInf * (9 / 10) * (1 - (9 / 10 : ℝ) ^ (k + 1))) *
            (3 ^ 2 / (1 : ℕ) + 3 ^ 2) +
          (1 - 9 / 10) / (9 / 10) * D 0 * 3 +
          (1 - 9 / 10) * D 0 * (3 + Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2))) ∧
      (Filter.limsup (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure)
          atTop ≤
        D 0 * adam.gradSqSup ^ ((1 : ℝ) / 4) /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * (9 / 10)) *
          Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2) +
        (1 / 1000) / (2 * Real.sqrt adam.secondMomentInf * (9 / 10)) *
          (3 ^ 2 / (1 : ℕ) + 3 ^ 2) +
        (1 - 9 / 10) / (9 / 10) * D 0 * 3 +
        (1 - 9 / 10) * D 0 * (3 + Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2))) := by
  intro adam D
  have hD : ∀ θ' j ω, ‖adam.params j ω - θ'‖ ≤ D θ' := fun θ' j ω ↦
    norm_params_sub_le_const_nine_tenths _ _ (fun _ ↦ by simp; norm_num)
      (fun k ω i ↦ by
        rw [secondMomentHat_eq_four _ _ (by norm_num) (by norm_num) k ω i]) θ' j ω
  refine ⟨isStationaryPoint_exampleLoss_zero, not_convexOn_exampleLoss, ?_, ?_⟩
  · exact (adam.thm_c1 exampleMeasure exampleLoss contDiff_exampleLoss
      (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
      (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
      (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
      (exampleAdam_lr _ _ _) (exampleAdam_beta1 _ _ _) (exampleAdam_beta2 _ _ _)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (secondMomentInf_pos _ _ (by norm_num) (by norm_num)) hD 0).1
  · exact (adam.cor_1 exampleMeasure exampleLoss contDiff_exampleLoss
      (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
      (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
      (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
      (exampleAdam_lr _ _ _) (exampleAdam_beta1 _ _ _) (exampleAdam_beta2 _ _ _)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (secondMomentInf_pos _ _ (by norm_num) (by norm_num)) hD 0).1

/-- Concrete `d = 2` nonconvex stochastic instantiation of Theorem 3.3 and
Corollary 3.4 with `a = 2`, `b₁ = 1 / 2`, `b₂ = 1` around `0`. -/
theorem example_thm_d1_cor_2 :
    let adam := exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2)) (diminishingBeta2 1)
    let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ 8 + ‖θ‖
    (∀ k : ℕ, 2 ≤ k →
      ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure ≤
        D 0 * adam.gradSqSup ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 2) /
            (adam.secondMomentInf ^ ((1 : ℝ) / 4) * ((k : ℝ) ^ ((1 : ℝ) / 2) - 1)) *
          Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2) +
        1 / (2 * Real.sqrt adam.secondMomentInf * ((k : ℝ) ^ ((1 : ℝ) / 2) - 1) *
            (k : ℝ) ^ ((2 : ℝ) + 1 / 2 - 2 * (1 / 2))) *
          (3 ^ 2 / (1 : ℕ) + 3 ^ 2) +
        1 / ((k : ℝ) ^ ((1 : ℝ) / 2) - 1) * D 0 * 3 +
        1 / (k : ℝ) ^ ((1 : ℝ) / 2) * D 0 * (3 + Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2))) ∧
    (Filter.limsup (fun k ↦ ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure)
        atTop ≤
      D 0 * adam.gradSqSup ^ ((1 : ℝ) / 4) / adam.secondMomentInf ^ ((1 : ℝ) / 4) *
        Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2)) := by
  intro adam D
  have hD : ∀ θ' j ω, ‖adam.params j ω - θ'‖ ≤ D θ' := fun θ' j ω ↦ by
    have h := norm_params_sub_le_two_mul (C := 4) (by norm_num) abs_params_le_four_dim θ' j ω
    dsimp only [D]; linarith
  refine ⟨?_, ?_⟩
  · exact (adam.thm_d1 exampleMeasure exampleLoss contDiff_exampleLoss
      (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
      (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
      (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
      (exampleAdam_lr _ _ _) (exampleAdam_beta1 _ _ _) (exampleAdam_beta2 _ _ _)
      (by norm_num) (by norm_num) (secondMomentInf_pos_dim _ _ _) hD 0).1
  · exact (adam.cor_2 exampleMeasure exampleLoss contDiff_exampleLoss
      (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
      (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
      (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
      (exampleAdam_lr _ _ _) (exampleAdam_beta1 _ _ _) (exampleAdam_beta2 _ _ _)
      (by norm_num) (by norm_num) (by norm_num) (secondMomentInf_pos_dim _ _ _) hD 0).1

/-- Concrete `d = 2` nonconvex stochastic instantiation of Theorem 3.5 at
`α = 10^{-3}`, `β₁ = 0.9`, `β₂ = 0.999` under Condition `\eqref{max_1}`. -/
theorem example_thm_c2 {K : ℕ} (hK : 1 ≤ K) :
    let adam := exampleAdam (constLr (1 / 1000)) (constLr (9 / 10)) (constLr (999 / 1000))
    let D : ℝ := 204 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure ≤
      (2 : ℝ) * adam.coordDiffSqSup 0 * Real.sqrt adam.gradSqSup *
          (1 - (9 / 10 : ℝ) ^ (K + 1)) /
        (2 * (1 / 1000) * (9 / 10) * Real.sqrt (1 - (999 / 1000 : ℝ)) * (K : ℝ)) +
      (1 / 1000) / (2 * Real.sqrt adam.secondMomentInf * (9 / 10) * (1 - 9 / 10)) *
        (3 ^ 2 / (1 : ℕ) + 3 ^ 2) +
      (1 - 9 / 10) / (9 / 10) * D * 3 +
      (1 - 9 / 10) * D * (3 + Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2)) := by
  intro adam D
  exact adam.thm_c2_firstMoment exampleMeasure exampleLoss contDiff_exampleLoss
    (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
    (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
    (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
    (exampleAdam_lr _ _ _) (by norm_num)
    (exampleAdam_beta1 _ _ _) (by norm_num) (by norm_num)
    (exampleAdam_beta2 _ _ _) (by norm_num) (by norm_num)
    (secondMomentInf_pos _ _ (by norm_num) (by norm_num))
    (isMonotoneSecondMomentHat_const _ _ (by norm_num) (by norm_num)) 0
    (norm_params_sub_le_const_nine_tenths _ _ (fun _ ↦ by simp; norm_num)
      (fun k ω i ↦ by rw [secondMomentHat_eq_four _ _ (by norm_num) (by norm_num) k ω i]) 0) hK

/-- Concrete `d = 2` nonconvex stochastic instantiation of Theorem 3.6 (`\label{c3}`, optimal
`b₂ = 1` specialization `thm_c3_opt`) at `α = 10^{-3}`, `β₁ = 0.9`. -/
theorem example_thm_c3 {K : ℕ} (hK : 1 ≤ K) :
    let adam := exampleAdam (constLr (1 / 1000)) (constLr (9 / 10)) (diminishingBeta2 1)
    let D : ℝ := 204 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure ≤
      ((2 : ℝ) * adam.coordDiffSqSup 0 * Real.sqrt adam.gradSqSup / (2 * (1 / 1000) * (9 / 10)) +
          (1 / 1000) / (Real.sqrt adam.secondMomentInf * (9 / 10) * (1 - 9 / 10)) *
            (3 ^ 2 / (1 : ℕ) + 3 ^ 2)) /
        Real.sqrt (K : ℝ) +
      (D * 3 + (9 / 10) * D * (3 + Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2))) *
        ((1 - 9 / 10) / (9 / 10)) := by
  intro adam D
  exact adam.thm_c3_opt exampleMeasure exampleLoss contDiff_exampleLoss
    (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
    (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
    (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
    (exampleAdam_lr _ _ _) (by norm_num)
    (exampleAdam_beta1 _ _ _) (by norm_num) (by norm_num) (exampleAdam_beta2 _ _ _)
    (secondMomentInf_pos_dim _ _ _) (isMonotoneSecondMomentHat_dim _ _ one_pos) 0
    (norm_params_sub_le_const_nine_tenths _ _ (fun _ ↦ by simp; norm_num)
      (four_le_secondMomentHat_dim _ _ one_pos) 0) hK

/-- Concrete `d = 2` nonconvex stochastic instantiation of Theorem 3.7 (`\label{d2}`, optimal
`a = 1 / 2` specialization `thm_d2_opt`) at `β₁ = 0.9`, `β₂ = 0.999`. -/
theorem example_thm_d2 {K : ℕ} (hK : 1 ≤ K) :
    let adam := exampleAdam (diminishingLr (1 / 2)) (constLr (9 / 10)) (constLr (999 / 1000))
    let D : ℝ := 204 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure ≤
      ((2 : ℝ) * adam.coordDiffSqSup 0 * Real.sqrt adam.gradSqSup /
          (2 * (9 / 10) * Real.sqrt (1 - (999 / 1000 : ℝ))) +
        1 / (Real.sqrt adam.secondMomentInf * (9 / 10) * (1 - 9 / 10)) *
          (3 ^ 2 / (1 : ℕ) + 3 ^ 2)) /
        Real.sqrt (K : ℝ) +
      (D * 3 + (9 / 10) * D * (3 + Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2))) *
        ((1 - 9 / 10) / (9 / 10)) := by
  intro adam D
  exact adam.thm_d2_opt exampleMeasure exampleLoss contDiff_exampleLoss
    (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
    (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
    (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
    (exampleAdam_lr _ _ _)
    (exampleAdam_beta1 _ _ _) (by norm_num) (by norm_num)
    (exampleAdam_beta2 _ _ _) (by norm_num) (by norm_num)
    (secondMomentInf_pos _ _ (by norm_num) (by norm_num))
    (isMonotoneSecondMomentHat_const _ _ (by norm_num) (by norm_num)) 0
    (norm_params_sub_le_const_nine_tenths _ _ (diminishingLr_in_unit (by norm_num))
      (fun k ω i ↦ by rw [secondMomentHat_eq_four _ _ (by norm_num) (by norm_num) k ω i]) 0) hK

/-- Concrete `d = 2` nonconvex stochastic instantiation of Theorem 3.8 (`\label{d3}`, optimal
`a = 1 / 4`, `b₂ = 1 / 2` specialization `thm_d3_opt`) at `β₁ = 0.9`. -/
theorem example_thm_d3 {K : ℕ} (hK : 1 ≤ K) :
    let adam :=
      exampleAdam (diminishingLrZero (1 / 4)) (constLr (9 / 10)) (diminishingBeta2 (1 / 2))
    let D : ℝ := 204 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ⟪adam.firstMoment k ω, adam.params k ω - 0⟫_ℝ ∂exampleMeasure ≤
      ((2 : ℝ) * adam.coordDiffSqSup 0 * Real.sqrt adam.gradSqSup / (2 * (9 / 10)) +
          (3 ^ 2 / (1 : ℕ) + 3 ^ 2) /
            (Real.sqrt adam.secondMomentInf * (9 / 10) * (1 - 9 / 10))) /
        Real.sqrt (K : ℝ) +
      (D * 3 + (9 / 10) * D * (3 + Real.sqrt (3 ^ 2 / (1 : ℕ) + 3 ^ 2))) *
        ((1 - 9 / 10) / (9 / 10)) := by
  intro adam D
  exact adam.thm_d3_opt exampleMeasure exampleLoss contDiff_exampleLoss
    (exampleAdam_measurable_uncurry _ _ _) (exampleAdam_measurable_sample _ _ _)
    (exampleAdam_iIndepFun _ _ _) (exampleAdam_unbiased _ _ _) (exampleAdam_variance _ _ _)
    (fun k ω ↦ norm_gradient_exampleLoss_le _) (norm_grad_le_three _ _ _)
    (exampleAdam_lr _ _ _) (by norm_num)
    (exampleAdam_beta1 _ _ _) (by norm_num) (by norm_num)
    (exampleAdam_beta2 _ _ _) (by norm_num) (by norm_num)
    (secondMomentInf_pos_dim _ _ _) (isMonotoneSecondMomentHat_dim _ _ (by norm_num)) 0
    (norm_params_sub_le_const_nine_tenths _ _ (diminishingLrZero_in_unit (by norm_num))
      (four_le_secondMomentHat_dim _ _ (by norm_num)) 0) hK

/-- Live `StochasticAdam` trajectory witness for the Appendix A `\eqref{int}` proof-step
discrepancy (`arXiv:2206.13290v1` lines 1850--1868): on `exampleAdam` under schedule
`\eqref{constant_lr_1}` with `α = 1`, `β₁ = 9 / 10`, `b₂ = 3 / 2 ∈ (0, 2)` (satisfying
`(S1)`--`(S3)`, `(A1)`--`(A2)`, `0 < v_*`, and Condition `\eqref{max_1}`), at `K = 625`, the
Cesaro step sum `K^{-1} ∑_{k=1}^K α_k √(1 - β_{2k}^{k+1})` strictly exceeds `2 α / K^{b₂ / 2}`. -/
theorem example_erratum_int_step :
    let adam := exampleAdam (constLr 1) (constLr (9 / 10)) (diminishingBeta2 (3 / 2))
    adam.IsMonotoneSecondMomentHat ∧ 0 < adam.secondMomentInf ∧
      (∀ θ : EuclideanSpace ℝ (Fin 2), ∃ D : ℝ, ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) ∧
      2 * (1 : ℝ) / (625 : ℝ) ^ (((3 : ℝ) / 2) / 2) <
        (1 / (625 : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) 625,
          adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)) := by
  intro adam
  refine ⟨isMonotoneSecondMomentHat_dim _ _ (by norm_num), secondMomentInf_pos_dim _ _ _,
    exists_norm_params_sub_le_of_const_beta1 _ _ (by norm_num) (by norm_num)
      (fun _ ↦ by simp) (four_le_secondMomentHat_dim _ _ (by norm_num)), ?_⟩
  have hsum_eq : (∑ k ∈ Finset.Icc (1 : ℕ) 625,
        adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1))) =
      ∑ k ∈ Finset.Icc (1 : ℕ) 625, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) ≤ k := by positivity
    simp only [adam, exampleAdam_lr, exampleAdam_beta2, constLr_apply, one_mul]
    rw [one_sub_diminishingBeta2_pow_succ (by norm_num) hk1, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hkpos]
    norm_num
  rw [hsum_eq, show ((3 : ℝ) / 2) / 2 = (3 : ℝ) / 4 by norm_num, mul_one]
  have h16 : ((16 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h81 : ((81 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 27 := by
    rw [show ((81 : ℕ) : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h256 : ((256 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 64 := by
    rw [show ((256 : ℕ) : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h625 : ((625 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 125 := by
    rw [show ((625 : ℕ) : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hblock : ∀ {N a b : ℕ} {c : ℝ}, ((N : ℝ) ^ ((3 : ℝ) / 4)) = c → 1 ≤ a → b ≤ N →
      ((b + 1 - a : ℕ) : ℝ) / c ≤ ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    intro N a b c hN ha hbN
    have hterm : ∀ k ∈ Finset.Icc a b, (1 / c : ℝ) ≤ (k : ℝ) ^ (-((3 : ℝ) / 4)) := fun k hk ↦ by
      have hk1 : 1 ≤ k := le_trans ha (Finset.mem_Icc.mp hk).1
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast le_trans (Finset.mem_Icc.mp hk).2 hbN
      rw [Real.rpow_neg (by positivity), one_div, ← hN]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hkN (by norm_num))
    have hle := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
    simpa only [div_eq_mul_inv, one_mul] using hle
  have b1 : (16 : ℝ) / 8 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 16, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using hblock h16 (by omega : 1 ≤ 1) (by omega : 16 ≤ 16)
  have b2 : (65 : ℝ) / 27 ≤ ∑ k ∈ Finset.Icc (17 : ℕ) 81, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using hblock h81 (by omega : 1 ≤ 17) (by omega : 81 ≤ 81)
  have b3 : (175 : ℝ) / 64 ≤ ∑ k ∈ Finset.Icc (82 : ℕ) 256, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using hblock h256 (by omega : 1 ≤ 82) (by omega : 256 ≤ 256)
  have b4 : (369 : ℝ) / 125 ≤ ∑ k ∈ Finset.Icc (257 : ℕ) 625, (k : ℝ) ^ (-((3 : ℝ) / 4)) := by
    simpa using hblock h625 (by omega : 1 ≤ 257) (by omega : 625 ≤ 625)
  have hsplit : ∑ k ∈ Finset.Icc (1 : ℕ) 625, (k : ℝ) ^ (-((3 : ℝ) / 4)) =
      (∑ k ∈ Finset.Icc (1 : ℕ) 16, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Icc (17 : ℕ) 81, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Icc (82 : ℕ) 256, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Icc (257 : ℕ) 625, (k : ℝ) ^ (-((3 : ℝ) / 4))) := by
    change (∑ k ∈ Finset.Ico (1 : ℕ) 626, (k : ℝ) ^ (-((3 : ℝ) / 4))) =
      (∑ k ∈ Finset.Ico (1 : ℕ) 17, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Ico (17 : ℕ) 82, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Ico (82 : ℕ) 257, (k : ℝ) ^ (-((3 : ℝ) / 4))) +
      (∑ k ∈ Finset.Ico (257 : ℕ) 626, (k : ℝ) ^ (-((3 : ℝ) / 4)))
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 257) (by omega : 257 ≤ 626),
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 82) (by omega : 82 ≤ 257),
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 17) (by omega : 17 ≤ 82)]
  rw [show (625 : ℝ) ^ ((3 : ℝ) / 4) = 125 from h625, hsplit]
  linarith

/-- Live `StochasticAdam` trajectory witness for the Appendix A.4 diminishing-schedule exponent
discrepancy (`arXiv:2206.13290v1` lines 590 and 1718--1728): on `exampleAdam` under schedule
`\eqref{diminishing_lr}` with `a = 2`, `b₁ = 1 / 2`, `b₂ = 1` (satisfying `(S1)`--`(S3)`,
`(A1)`--`(A2)`, `0 < v_*`, and `a - b₁ + b₂ / 2 = 2 > 0`), at step `k = 16`, the Lemma A.5 factor
`1 / adam.beta1 16 + 2 * (1 - adam.beta1 16)` strictly exceeds the compiled `D_4 + D_5`
coefficient `16^{-b₁} + (16^{b₁^2} + 2 · 16^{b₁} - 2) / (16^{b₁} (16^{b₁} - 1))`. -/
theorem example_erratum_d1_step :
    let adam := exampleAdam (diminishingLr 2) (diminishingBeta1 (1 / 2)) (diminishingBeta2 1)
    0 < adam.secondMomentInf ∧
      (∀ θ : EuclideanSpace ℝ (Fin 2), ∃ D : ℝ, ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) ∧
      (16 : ℝ) ^ (-((1 : ℝ) / 2)) +
          ((16 : ℝ) ^ (((1 : ℝ) / 2) ^ 2) + 2 * (16 : ℝ) ^ ((1 : ℝ) / 2) - 2) /
            ((16 : ℝ) ^ ((1 : ℝ) / 2) * ((16 : ℝ) ^ ((1 : ℝ) / 2) - 1)) <
        1 / adam.beta1 16 + 2 * (1 - adam.beta1 16) := by
  intro adam
  refine ⟨secondMomentInf_pos_dim _ _ _, exists_norm_params_sub_le_dim, ?_⟩
  simp only [adam, exampleAdam_beta1, show (16 : ℕ) = 15 + 1 by rfl, diminishingBeta1_succ]
  push_cast
  have h16_half : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h16_quarter : (16 : ℝ) ^ (((1 : ℝ) / 2) ^ 2) = 2 := by
    rw [show (((1 : ℝ) / 2) ^ 2 : ℝ) = (1 : ℝ) / 4 by norm_num,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h16_neg : (16 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), h16_half, one_div]
  rw [show (15 : ℝ) + 1 = 16 by norm_num, h16_half, h16_quarter, h16_neg]
  norm_num

end Papers.arxiv_2206_13290
