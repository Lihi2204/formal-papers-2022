module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindon Roberts, Edward Smyth, "A simplified
   convergence theory for Byzantine resilient stochastic gradient descent", arXiv:2208.11879
   (v1), https://arxiv.org/abs/2208.11879, DOI: https://doi.org/10.1016/j.ejco.2022.100038.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11879.DescentRecurrence

/-!
# Main Convergence Theorem and Probabilistic Iterate Selection for BRSGD

Formalization of Theorem 3.4 and Corollary 3.6 from Section 3 and Section 3.1 of Lindon Roberts
and Edward Smyth, *A Simplified Convergence Theory for Byzantine Resilient Stochastic Gradient
Descent* (`arXiv:2208.11879v1`):

1. **Finite-$K$ expected squared gradient bounds** (equations (3.44), (3.51)–(3.52), and (4.6)):
   `inf'_scaledExpectedGradSq_le_exp_mul`,
   `expectedSelectedIterate_scaledExpectedGradSq_le_exp_mul`, and
   `expectedSelectedIterate_scaledExpectedGradSq_le_exp_tsum_mul`.
2. **Discrete and minimum-iterate Jensen inequalities**:
   `sq_expectedSelectedIterate_le`,
   `one_sub_sin_mul_sq_expectedSelectedIterate_expectedGradNorm_le`, and
   `one_sub_sin_mul_sq_inf'_expectedGradNorm_le`.
3. **Theorem 3.4** (equation (3.15)):
   under Assumptions 2.2 (or Remark 2.3), 3.1, and 3.2, for any non-increasing positive step-size
   sequence $\{\alpha_k\}$ satisfying $\alpha_0 \le \frac{1 - \sin(\alpha)}{L B'}$,
   $\sum_{k=0}^\infty \alpha_k^2 < \infty$, and $\lim_{K \to \infty} \frac{1}{K \alpha_{K-1}} = 0$,
   $\lim_{K \to \infty} \left(\min_{0 \le k \le K-1} \mathbb{E}[\|\nabla F(w_k)\|]\right) = 0$
   (`thm_main_convergence`, `thm_main_convergence_inf'`,
   `thm_main_convergence_of_alphaByzantineResilient`).
4. **Corollary 3.6** (equation (3.50)):
   under the same assumptions, if $R_K \in \{0, \dots, K-1\}$ is sampled according to
   equation (3.46), then $\lim_{K \to \infty} \mathbb{E}[\|\nabla F(w_{R_K})\|] = 0$
   (`cor_convergence_random_iterate`,
   `cor_convergence_random_iterate_of_alphaByzantineResilient`,
   `cor_convergence_random_iterate_prod`).

## Main declarations

* `Papers.arxiv_2208_11879.inf'_scaledExpectedGradSq_le_exp_mul`,
  `Papers.arxiv_2208_11879.expectedSelectedIterate_scaledExpectedGradSq_le_exp_mul`,
  `Papers.arxiv_2208_11879.expectedSelectedIterate_scaledExpectedGradSq_le_exp_tsum_mul`:
  finite-$K$ upper bounds on $\min_{0 \le k \le K-1} r_k$ and $\mathbb{E}[r_{R_K}]$.
* `Papers.arxiv_2208_11879.tendsto_expectedSelectedIterate_scaledExpectedGradSq_zero`,
  `Papers.arxiv_2208_11879.tendsto_sInf_scaledExpectedGradSq_zero`:
  equations (3.45) and (3.52).
* `Papers.arxiv_2208_11879.thm_main_convergence`,
  `Papers.arxiv_2208_11879.thm_main_convergence_inf'`,
  `Papers.arxiv_2208_11879.thm_main_convergence_of_alphaByzantineResilient`:
  Theorem 3.4 (equation (3.15)).
* `Papers.arxiv_2208_11879.cor_convergence_random_iterate`,
  `Papers.arxiv_2208_11879.cor_convergence_random_iterate_of_alphaByzantineResilient`,
  `Papers.arxiv_2208_11879.cor_convergence_random_iterate_prod`:
  Corollary 3.6 (equation (3.50)).

## Source correspondence

From `arXiv:2208.11879v1`, Section 3 & 3.1:

* Theorem 3.4 (equation (3.15)) and proof equations (3.41)–(3.45).
* Corollary 3.6 (equation (3.50)) and proof equations (3.51)–(3.52).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace Gradient Topology BigOperators

/-! ### Theorem 3.4 and Corollary 3.6: Main convergence and random iterate selection -/

section MainConvergence

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}

/-- Finite-$K$ upper bound on $\min_{0 \le k \le K-1} r_k$ for BRSGD (Section 3, equations
(3.26)–(3.33), and Section 4, equation (4.6), line 631):
$\min_{0 \le k \le K-1} r_k \le
\frac{\exp(L A' Q_K) (2 \delta_0 + L C' Q_K)}{K \alpha_{K-1}}$,
where $A' = A E$, $C' = C E$, and $Q_K = \sum_{k=0}^{K-1} \alpha_k^2$. -/
theorem inf'_scaledExpectedGradSq_le_exp_mul [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    {K : ℕ} (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
        (scaledExpectedGradSq μ F w α) ≤
      Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) *
        (2 * expectedSuboptimality μ F F_low w 0 +
          L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) /
        ((K : ℝ) * step (K - 1)) :=
  inf'_le_exp_sum_sq_mul_of_recurrence
    hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
    (mul_nonneg hgrad.c_nonneg hres.e_pos.le)
    hproc.step_pos hanti (expectedSuboptimality_nonneg hF w)
    (half_step_mul_scaledExpectedGradSq_le hF hproc hres hgrad hanti hstep0) hK

/-- Finite-$K$ upper bound on $\mathbb{E}[r_{R_K}]$ for BRSGD with probabilistic iterate selection
(Section 3.1, equations (3.41)–(3.42), lines 585–590, and Remark 4.2, line 643):
$\mathbb{E}[r_{R_K}] \le \frac{\exp(L A' Q_K) (2 \delta_0 + L C' Q_K)}{K \alpha_{K-1}}$. -/
theorem expectedSelectedIterate_scaledExpectedGradSq_le_exp_mul [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    {K : ℕ} (hK : 0 < K) :
    expectedSelectedIterate L (A_sm * E) (step 0) step K
        (scaledExpectedGradSq μ F w α) ≤
      Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) *
        (2 * expectedSuboptimality μ F F_low w 0 +
          L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) /
        ((K : ℝ) * step (K - 1)) :=
  expectedSelectedIterate_le_exp_sum_sq_mul_of_recurrence
    hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
    (mul_nonneg hgrad.c_nonneg hres.e_pos.le)
    hproc.step_pos hanti (expectedSuboptimality_nonneg hF w)
    (half_step_mul_scaledExpectedGradSq_le hF hproc hres hgrad hanti hstep0) hK

/-- Uniform finite-$K$ bound by $Q = \sum_{k=0}^\infty \alpha_k^2$ (equation (3.35),
`\label{eq_nearly_done}`, line 532):
$\mathbb{E}[r_{R_K}] \le \exp(L A' Q) (2 \delta_0 + L C' Q) \frac{1}{K \alpha_{K-1}}$. -/
theorem expectedSelectedIterate_scaledExpectedGradSq_le_exp_tsum_mul [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    (hsum : Summable (fun k ↦ (step k) ^ 2)) {K : ℕ} (hK : 0 < K) :
    expectedSelectedIterate L (A_sm * E) (step 0) step K
        (scaledExpectedGradSq μ F w α) ≤
      (Real.exp (L * (A_sm * E) * ∑' k, (step k) ^ 2) *
        (2 * expectedSuboptimality μ F F_low w 0 +
          L * (C_sm * E) * ∑' k, (step k) ^ 2)) *
        (1 / ((K : ℝ) * step (K - 1))) := by
  have h1 :=
    expectedSelectedIterate_scaledExpectedGradSq_le_exp_mul hF hproc hres hgrad
      hanti hstep0 hK
  have hQ_le : ∑ k ∈ Finset.range K, (step k) ^ 2 ≤ ∑' k, (step k) ^ 2 :=
    hsum.sum_le_tsum (Finset.range K) fun k _ ↦ sq_nonneg (step k)
  have hQK_nonneg : 0 ≤ ∑ k ∈ Finset.range K, (step k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg (step k)
  have hLA_nonneg : 0 ≤ L * (A_sm * E) :=
    mul_nonneg hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
  have hLC_nonneg : 0 ≤ L * (C_sm * E) :=
    mul_nonneg hF.nonneg_L (mul_nonneg hgrad.c_nonneg hres.e_pos.le)
  have hd0_nonneg : 0 ≤ expectedSuboptimality μ F F_low w 0 :=
    expectedSuboptimality_nonneg hF w 0
  have hexp_le :
      Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) ≤
        Real.exp (L * (A_sm * E) * ∑' k, (step k) ^ 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hQ_le hLA_nonneg)
  have hfactor_le :
      2 * expectedSuboptimality μ F F_low w 0 +
          L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2 ≤
        2 * expectedSuboptimality μ F F_low w 0 +
          L * (C_sm * E) * ∑' k, (step k) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hQ_le hLC_nonneg]
  have hfactor_nonneg :
      0 ≤ 2 * expectedSuboptimality μ F F_low w 0 +
            L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2 := by
    have : 0 ≤ L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2 :=
      mul_nonneg hLC_nonneg hQK_nonneg
    linarith
  have hprod_le :
      Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) ≤
        Real.exp (L * (A_sm * E) * ∑' k, (step k) ^ 2) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            L * (C_sm * E) * ∑' k, (step k) ^ 2) :=
    mul_le_mul hexp_le hfactor_le hfactor_nonneg (Real.exp_pos _).le
  have hKstep_pos : 0 < (K : ℝ) * step (K - 1) :=
    mul_pos (Nat.cast_pos.2 hK) (hproc.step_pos (K - 1))
  calc
    expectedSelectedIterate L (A_sm * E) (step 0) step K
        (scaledExpectedGradSq μ F w α)
        ≤ Real.exp (L * (A_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) *
            (2 * expectedSuboptimality μ F F_low w 0 +
              L * (C_sm * E) * ∑ k ∈ Finset.range K, (step k) ^ 2) /
            ((K : ℝ) * step (K - 1)) := h1
    _ ≤ Real.exp (L * (A_sm * E) * ∑' k, (step k) ^ 2) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            L * (C_sm * E) * ∑' k, (step k) ^ 2) /
          ((K : ℝ) * step (K - 1)) :=
      div_le_div_of_nonneg_right hprod_le hKstep_pos.le
    _ = (Real.exp (L * (A_sm * E) * ∑' k, (step k) ^ 2) *
          (2 * expectedSuboptimality μ F F_low w 0 +
            L * (C_sm * E) * ∑' k, (step k) ^ 2)) *
          (1 / ((K : ℝ) * step (K - 1))) := by
      ring

/-- Discrete Jensen inequality for `expectedSelectedIterate` (Section 3.1, line 592):
for any $K \ge 1$ and sequence $\{x_k\}$,
$(\mathbb{E}[x_{R_K}])^2 \le \mathbb{E}[x_{R_K}^2]$. -/
theorem sq_expectedSelectedIterate_le {L A' a_neg1 : ℝ} {a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA' : 0 ≤ A') (ha_neg1 : 0 < a_neg1) (ha : ∀ k, 0 < a k)
    (x : ℕ → ℝ) {K : ℕ} (hK : 0 < K) :
    (expectedSelectedIterate L A' a_neg1 a K x) ^ 2 ≤
      expectedSelectedIterate L A' a_neg1 a K (fun k ↦ (x k) ^ 2) := by
  let p := iterateSelectionProb L A' a_neg1 a K
  let m := expectedSelectedIterate L A' a_neg1 a K x
  have hp_nonneg : ∀ k, 0 ≤ p k :=
    fun k ↦ (iterateSelectionProb_pos hL hA' ha_neg1 ha hK k).le
  have hp_sum : ∑ k ∈ Finset.range K, p k = 1 :=
    sum_iterateSelectionProb_eq_one hL hA' ha_neg1 ha hK
  have hpt : ∀ k ∈ Finset.range K, p k * (2 * m * x k - m ^ 2) ≤ p k * (x k) ^ 2 := by
    intro k _
    refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg k)
    have : 0 ≤ (x k - m) ^ 2 := sq_nonneg _
    linarith
  have hsum := Finset.sum_le_sum hpt
  have hlhs : ∑ k ∈ Finset.range K, p k * (2 * m * x k - m ^ 2) = m ^ 2 := by
    calc
      ∑ k ∈ Finset.range K, p k * (2 * m * x k - m ^ 2)
          = 2 * m * (∑ k ∈ Finset.range K, p k * x k) -
              m ^ 2 * (∑ k ∈ Finset.range K, p k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      _ = 2 * m * m - m ^ 2 * 1 := by
        rw [hp_sum]
        rfl
      _ = m ^ 2 := by ring
  exact hlhs.symm.trans_le hsum

/-- Random-iterate Jensen inequality (Section 3.1, line 592):
$(1 - \sin(\alpha)) (\mathbb{E}[\|\nabla F(w_{R_K})\|])^2 \le \mathbb{E}[r_{R_K}]$. -/
theorem one_sub_sin_mul_sq_expectedSelectedIterate_expectedGradNorm_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α A' a_neg1 : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) (hA' : 0 ≤ A') (ha_neg1 : 0 < a_neg1)
    {K : ℕ} (hK : 0 < K) :
    (1 - Real.sin α) *
        (expectedSelectedIterate L A' a_neg1 step K (expectedGradNorm μ F w)) ^ 2 ≤
      expectedSelectedIterate L A' a_neg1 step K (scaledExpectedGradSq μ F w α) := by
  have hdisc :=
    sq_expectedSelectedIterate_le hF.nonneg_L hA' ha_neg1 hproc.step_pos
      (expectedGradNorm μ F w) hK
  have h1 :
      (1 - Real.sin α) *
          (expectedSelectedIterate L A' a_neg1 step K (expectedGradNorm μ F w)) ^ 2 ≤
        (1 - Real.sin α) *
          expectedSelectedIterate L A' a_neg1 step K
            (fun k ↦ (expectedGradNorm μ F w k) ^ 2) :=
    mul_le_mul_of_nonneg_left hdisc (one_sub_sin_pos hα0 hα).le
  have h2 :
      (1 - Real.sin α) *
          expectedSelectedIterate L A' a_neg1 step K
            (fun k ↦ (expectedGradNorm μ F w k) ^ 2) ≤
        expectedSelectedIterate L A' a_neg1 step K (scaledExpectedGradSq μ F w α) := by
    rw [expectedSelectedIterate_def, expectedSelectedIterate_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hp : 0 ≤ iterateSelectionProb L A' a_neg1 step K k :=
      (iterateSelectionProb_pos hF.nonneg_L hA' ha_neg1 hproc.step_pos hK k).le
    have hj := one_sub_sin_mul_sq_expectedGradNorm_le hF hproc hα0 hα k
    calc
      (1 - Real.sin α) *
          (iterateSelectionProb L A' a_neg1 step K k * (expectedGradNorm μ F w k) ^ 2)
          = iterateSelectionProb L A' a_neg1 step K k *
              ((1 - Real.sin α) * (expectedGradNorm μ F w k) ^ 2) := by ring
      _ ≤ iterateSelectionProb L A' a_neg1 step K k * scaledExpectedGradSq μ F w α k :=
        mul_le_mul_of_nonneg_left hj hp
  exact h1.trans h2

/-- Minimum-iterate Jensen inequality (Section 3, line 538, and Section 4, line 633):
for any $K \ge 1$,
$(1 - \sin(\alpha)) \left(\min_{0 \le k \le K-1} \mathbb{E}[\|\nabla F(w_k)\|]\right)^2 \le
\min_{0 \le k \le K-1} r_k$. -/
theorem one_sub_sin_mul_sq_inf'_expectedGradNorm_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α : ℝ} {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) {K : ℕ} (hK : 0 < K) :
    (1 - Real.sin α) *
        ((Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
          (expectedGradNorm μ F w)) ^ 2 ≤
      (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne')
        (scaledExpectedGradSq μ F w α) := by
  let g_min :=
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') (expectedGradNorm μ F w)
  have hg_min_nonneg : 0 ≤ g_min := by
    rw [Finset.le_inf'_iff]
    intro k _
    exact expectedGradNorm_nonneg F w k
  rw [Finset.le_inf'_iff]
  intro k hk
  have hle : g_min ≤ expectedGradNorm μ F w k := Finset.inf'_le _ hk
  have hsq : g_min ^ 2 ≤ (expectedGradNorm μ F w k) ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_nonneg hg_min_nonneg,
      abs_of_nonneg (expectedGradNorm_nonneg F w k)])
  calc
    (1 - Real.sin α) * g_min ^ 2
        ≤ (1 - Real.sin α) * (expectedGradNorm μ F w k) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (one_sub_sin_pos hα0 hα).le
    _ ≤ scaledExpectedGradSq μ F w α k :=
      one_sub_sin_mul_sq_expectedGradNorm_le hF hproc hα0 hα k

/-- Equation (3.42) (Section 3.1, line 590):
$\lim_{K \to \infty} \mathbb{E}[r_{R_K}] = 0$. -/
theorem tendsto_expectedSelectedIterate_scaledExpectedGradSq_zero [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦
        expectedSelectedIterate L (A_sm * E) (step 0) step K
          (scaledExpectedGradSq μ F w α))
      atTop (nhds 0) := by
  let M :=
    Real.exp (L * (A_sm * E) * ∑' k, (step k) ^ 2) *
      (2 * expectedSuboptimality μ F F_low w 0 +
        L * (C_sm * E) * ∑' k, (step k) ^ 2)
  have hupper_tendsto :
      Tendsto (fun K : ℕ ↦ M * (1 / ((K : ℝ) * step (K - 1)))) atTop (nhds 0) := by
    simpa [mul_zero] using hlim.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · refine Eventually.of_forall fun K ↦ ?_
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hW : 0 ≤ weightingSeq L (A_sm * E) (step 0) step k :=
      (weightingSeq_pos hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
        (hproc.step_pos 0) hproc.step_pos k).le
    have hsumW : 0 ≤ ∑ i ∈ Finset.range K, weightingSeq L (A_sm * E) (step 0) step i :=
      Finset.sum_nonneg fun i _ ↦
        (weightingSeq_pos hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
          (hproc.step_pos 0) hproc.step_pos i).le
    exact mul_nonneg (div_nonneg hW hsumW)
      (scaledExpectedGradSq_nonneg w hres.alpha_nonneg hres.alpha_lt_pi_div_two k)
  · filter_upwards [eventually_gt_atTop 0] with K hK
    exact expectedSelectedIterate_scaledExpectedGradSq_le_exp_tsum_mul
      hF hproc hres hgrad hanti hstep0 hsum hK

/-- Helper lemma: if $0 < c$, $0 \le u_K$ eventually, and $c u_K^2 \le v_K$ eventually with
$v_K \to 0$, then $u_K \to 0$. -/
private theorem tendsto_zero_of_mul_sq_le {c : ℝ} {u v : ℕ → ℝ}
    (hc : 0 < c) (hu_nonneg : ∀ᶠ K in atTop, 0 ≤ u K)
    (hle : ∀ᶠ K in atTop, c * (u K) ^ 2 ≤ v K)
    (hv : Tendsto v atTop (nhds 0)) :
    Tendsto u atTop (nhds 0) := by
  have hdiv : Tendsto (fun K ↦ Real.sqrt (v K / c)) atTop (nhds 0) := by
    have h1 : Tendsto (fun K ↦ v K / c) atTop (nhds (0 / c)) := hv.div_const c
    rw [zero_div] at h1
    have h2 : Tendsto (fun K ↦ Real.sqrt (v K / c)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv hu_nonneg ?_
  filter_upwards [hu_nonneg, hle] with K hu0 hK
  have hsq_le : (u K) ^ 2 ≤ v K / c := (le_div_iff₀' hc).2 hK
  calc
    u K = Real.sqrt ((u K) ^ 2) := (Real.sqrt_sq hu0).symm
    _ ≤ Real.sqrt (v K / c) := Real.sqrt_le_sqrt hsq_le

/-- **Equation (3.36)** (Section 3, line 536):
$\lim_{K \to \infty} \left(\min_{0 \le k \le K-1} (1 - \sin(\alpha))
\mathbb{E}[\|\nabla F(w_k)\|^2]\right) = 0$. -/
theorem tendsto_sInf_scaledExpectedGradSq_zero [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦ sInf ((scaledExpectedGradSq μ F w α) '' Set.Iio K))
      atTop (nhds 0) := by
  have hexp :=
    tendsto_expectedSelectedIterate_scaledExpectedGradSq_zero
      hF hproc hres hgrad hanti hstep0 hsum hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with K hK
    rw [← inf'_range_eq_sInf_image_Iio _ hK, Finset.le_inf'_iff]
    intro k _
    exact scaledExpectedGradSq_nonneg w hres.alpha_nonneg hres.alpha_lt_pi_div_two k
  · filter_upwards [eventually_gt_atTop 0] with K hK
    rw [← inf'_range_eq_sInf_image_Iio _ hK]
    exact inf'_range_le_expectedSelectedIterate
      hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le) (hproc.step_pos 0) hproc.step_pos
      (scaledExpectedGradSq μ F w α) hK

/-- **Theorem 3.4** (`\label{thm_main_convergence}`, lines 417–424):
Suppose Assumptions 2.2 (via Remark 2.3, equation (2.6) `\label{eq_resilient_agg_weaker}`),
3.1 (`\label{ass_new_smoothness}`), and 3.2 (`\label{ass_new_gradients}`) hold.
If we run Algorithm 1 (`\label{alg_brsgd}`) with a positive non-increasing learning rate sequence
$\{\alpha_k\}_{k \in \mathbb{N}}$ satisfying $\alpha_0 \le \frac{1 - \sin(\alpha)}{L B'}$
(where $B' = B E$), $\sum_{k=0}^\infty \alpha_k^2 < \infty$, and
$\lim_{K \to \infty} \frac{1}{K \alpha_{K-1}} = 0$, then
$$\lim_{K \to \infty} \left(\min_{0 \le k \le K-1} \mathbb{E}[\|\nabla F(w_k)\|]\right) = 0.$$ -/
theorem thm_main_convergence [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦ sInf ((expectedGradNorm μ F w) '' Set.Iio K))
      atTop (nhds 0) := by
  have hr :=
    tendsto_sInf_scaledExpectedGradSq_zero hF hproc hres hgrad hanti hstep0 hsum hlim
  refine tendsto_zero_of_mul_sq_le
    (one_sub_sin_pos hres.alpha_nonneg hres.alpha_lt_pi_div_two) ?_ ?_ hr
  · filter_upwards [eventually_gt_atTop 0] with K hK
    rw [← inf'_range_eq_sInf_image_Iio _ hK, Finset.le_inf'_iff]
    intro k _
    exact expectedGradNorm_nonneg F w k
  · filter_upwards [eventually_gt_atTop 0] with K hK
    rw [← inf'_range_eq_sInf_image_Iio (expectedGradNorm μ F w) hK,
      ← inf'_range_eq_sInf_image_Iio (scaledExpectedGradSq μ F w α) hK]
    exact one_sub_sin_mul_sq_inf'_expectedGradNorm_le
      hF hproc hres.alpha_nonneg hres.alpha_lt_pi_div_two hK

/-- `Finset.inf'` formulation of **Theorem 3.4** (`\label{thm_main_convergence}`):
$\lim_{K \to \infty} \left(\min_{0 \le k \le K} \mathbb{E}[\|\nabla F(w_k)\|]\right) = 0$. -/
theorem thm_main_convergence_inf' [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦
        (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (expectedGradNorm μ F w))
      atTop (nhds 0) := by
  have hmain := thm_main_convergence hF hproc hres hgrad hanti hstep0 hsum hlim
  have hshift :
      Tendsto (fun K : ℕ ↦ sInf ((expectedGradNorm μ F w) '' Set.Iio (K + 1))) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).2 hmain
  refine hshift.congr fun K ↦ ?_
  exact (inf'_range_eq_sInf_image_Iio (expectedGradNorm μ F w) (Nat.succ_pos K)).symm

/-- **Theorem 3.4** (`\label{thm_main_convergence}`) specialized directly to Assumption 2.2
(`IsAlphaByzantineResilient`, with $E = C_1 + C_2$ from Remark 2.3). -/
theorem thm_main_convergence_of_alphaByzantineResilient [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α C₁ C₂ A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * (C₁ + C₂))))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦ sInf ((expectedGradNorm μ F w) '' Set.Iio K))
      atTop (nhds 0) :=
  thm_main_convergence hF hproc
    (hres.toIsWeakByzantineResilient hproc.integrable_G hproc.integrable_sq_G)
    hgrad hanti hstep0 hsum hlim

/-- **Corollary 3.6** (`\label{cor_convergence_random_iterate}`, lines 575–581):
Suppose the assumptions of Theorem 3.4 hold, and for any $K \ge 1$ the random iterate index
$R_K \in \{0, \dots, K-1\}$ is distributed according to equation (3.37)
(`\label{eq_weighting_iterate}`). Then
$$\lim_{K \to \infty} \mathbb{E}[\|\nabla F(w_{R_K})\|] = 0.$$ -/
theorem cor_convergence_random_iterate [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦
        expectedSelectedIterate L (A_sm * E) (step 0) step K
          (expectedGradNorm μ F w))
      atTop (nhds 0) := by
  have hr :=
    tendsto_expectedSelectedIterate_scaledExpectedGradSq_zero
      hF hproc hres hgrad hanti hstep0 hsum hlim
  refine tendsto_zero_of_mul_sq_le
    (one_sub_sin_pos hres.alpha_nonneg hres.alpha_lt_pi_div_two) ?_ ?_ hr
  · filter_upwards [eventually_gt_atTop 0] with K hK
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg
      (iterateSelectionProb_pos hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le)
        (hproc.step_pos 0) hproc.step_pos hK k).le
      (expectedGradNorm_nonneg F w k)
  · filter_upwards [eventually_gt_atTop 0] with K hK
    exact one_sub_sin_mul_sq_expectedSelectedIterate_expectedGradNorm_le
      hF hproc hres.alpha_nonneg hres.alpha_lt_pi_div_two
      (mul_nonneg hgrad.a_nonneg hres.e_pos.le) (hproc.step_pos 0) hK

/-- **Corollary 3.6** (`\label{cor_convergence_random_iterate}`) specialized directly to
Assumption 2.2 (`IsAlphaByzantineResilient`). -/
theorem cor_convergence_random_iterate_of_alphaByzantineResilient [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α C₁ C₂ A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * (C₁ + C₂))))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦
        expectedSelectedIterate L (A_sm * (C₁ + C₂)) (step 0) step K
          (expectedGradNorm μ F w))
      atTop (nhds 0) :=
  cor_convergence_random_iterate hF hproc
    (hres.toIsWeakByzantineResilient hproc.integrable_G hproc.integrable_sq_G)
    hgrad hanti hstep0 hsum hlim

/-- Direct product-measure formulation of **Corollary 3.6**
(`\label{cor_convergence_random_iterate}`, equation (3.40), lines 575–581):
for $R_K \sim \nu_K = \mathrm{iterateSelectionMeasure}$ independent of the BRSGD trajectory on
$(\Omega \times \mathbb{N}, \mu \otimes \nu_K)$,
$$\lim_{K \to \infty} \mathbb{E}_{\omega, R_K}[\|\nabla F(w_{R_K}(\omega))\|] = 0.$$ -/
theorem cor_convergence_random_iterate_prod [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E)))
    (hsum : Summable (fun k ↦ (step k) ^ 2))
    (hlim : Tendsto (fun K : ℕ ↦ 1 / ((K : ℝ) * step (K - 1))) atTop (nhds 0)) :
    Tendsto
      (fun K : ℕ ↦
        ∫ p : Ω × ℕ, ‖∇ F (w p.2 p.1)‖
          ∂(μ.prod (iterateSelectionMeasure L (A_sm * E) (step 0) step K)))
      atTop (nhds 0) := by
  have hbase :=
    cor_convergence_random_iterate hF hproc hres hgrad hanti hstep0 hsum hlim
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  exact (integral_prod_iterateSelectionMeasure_eq
    hF.nonneg_L (mul_nonneg hgrad.a_nonneg hres.e_pos.le) (hproc.step_pos 0) hproc.step_pos hK
    (fun k ↦ hproc.integrable_norm_grad hF.lipschitzGrad k)).symm

end MainConvergence

end Papers.arxiv_2208_11879
