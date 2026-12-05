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

public import Papers.arxiv_2208_11879.WeightingSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Expected Descent Recurrence and Product Bounds for BRSGD

Formalization of the expected descent recurrence (equations (3.16)–(3.31)) and product/summation
bounds (equations (3.33)–(3.40)) from Section 3 of Lindon Roberts and Edward Smyth,
*A Simplified Convergence Theory for Byzantine Resilient Stochastic Gradient Descent*
(`arXiv:2208.11879v1`):

1. **One-step and expected descent recurrence** (equations (3.16)–(3.31)):
   pointwise $L$-smooth descent `obj_succ_le`, conditional second-moment bound
   `condExp_norm_A_sq_le` with $A' = A E$, $B' = B E$, $C' = C E$, total-expectation descent
   `expectedSuboptimality_succ_le` on $\delta_k := \mathbb{E}[F(w_k) - F_{\mathrm{low}}]$, and the
   weighted recurrence `half_step_mul_scaledExpectedGradSq_le` on
   $r_k := (1 - \sin(\alpha)) \mathbb{E}[\|\nabla F(w_k)\|^2]$.
2. **Product and summation bounds** (equations (3.33)–(3.40)):
   log-sum bound $\sum_{k=0}^{K-1} \log(1 + L A' \alpha_k^2) \le L A' Q_K \le L A' Q$,
   exponential product bound
   $\prod_{k=0}^{K-1} (1 + L A' \alpha_k^2) \le e^{L A' Q_K} \le e^{L A' Q}$,
   inverse-product bound $\prod_{j=0}^k (1 + L A' \alpha_j^2)^{-1} \le 1$, and deterministic
   finite-$K$ upper bounds `inf'_le_exp_sum_sq_mul_of_recurrence` and
   `expectedSelectedIterate_le_exp_sum_sq_mul_of_recurrence`.

## Main declarations

* `Papers.arxiv_2208_11879.expectedSuboptimality`,
  `Papers.arxiv_2208_11879.scaledExpectedGradSq`,
  `Papers.arxiv_2208_11879.expectedGradNorm`:
  $\delta_k = \mathbb{E}[F(w_k) - F_{\mathrm{low}}]$,
  $r_k = (1 - \sin(\alpha)) \mathbb{E}[\|\nabla F(w_k)\|^2]$, and
  $\mathbb{E}[\|\nabla F(w_k)\|]$.
* `Papers.arxiv_2208_11879.obj_succ_le`,
  `Papers.arxiv_2208_11879.condExp_norm_A_sq_le`,
  `Papers.arxiv_2208_11879.expectedSuboptimality_succ_le`,
  `Papers.arxiv_2208_11879.half_step_mul_scaledExpectedGradSq_le`:
  equations (3.16)–(3.31).
* `Papers.arxiv_2208_11879.sum_log_one_add_le`,
  `Papers.arxiv_2208_11879.tsum_log_one_add_le`,
  `Papers.arxiv_2208_11879.prod_one_add_le_exp_sum`,
  `Papers.arxiv_2208_11879.prod_one_add_le_exp_tsum`,
  `Papers.arxiv_2208_11879.prod_inv_one_add_le_one`,
  `Papers.arxiv_2208_11879.inf'_le_exp_sum_sq_mul_of_recurrence`,
  `Papers.arxiv_2208_11879.expectedSelectedIterate_le_exp_sum_sq_mul_of_recurrence`:
  equations (3.33)–(3.40).

## Source correspondence

From `arXiv:2208.11879v1`, Section 3:

* Proof of Theorem 3.4, equations (3.16)–(3.40).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace Gradient Topology BigOperators

/-! ### Step-by-step descent inequalities (equations (3.15)–(3.24)) -/

section DescentRecurrence

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d : ℕ}

/-- Pointwise one-step descent inequality (equations (3.15)–(3.16), lines 428–431):
for any $L$-smooth objective $F$ and BRSGD trajectory $w_{k+1} = w_k - \alpha_k A_k$,
$F(w_{k+1}) \le F(w_k) - \alpha_k \langle \nabla F(w_k), A_k \rangle +
\frac{L \alpha_k^2}{2} \|A_k\|^2$. -/
theorem obj_succ_le {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ} {L F_low : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (k : ℕ) (ω : Ω) :
    F (w (k + 1) ω) ≤
      F (w k ω) - step k * ⟪∇ F (w k ω), A k ω⟫ + L * (step k) ^ 2 / 2 * ‖A k ω‖ ^ 2 := by
  have h1 := hF.apply_le_add_inner_add_div_norm_sq (w k ω) (w (k + 1) ω)
  have hsub := hproc.sub_iterate_eq k ω
  have hnorm := hproc.norm_sub_iterate_sq k ω
  have hinner : ⟪∇ F (w k ω), w (k + 1) ω - w k ω⟫ = -(step k * ⟪∇ F (w k ω), A k ω⟫) := by
    rw [hsub, inner_neg_right, inner_smul_right]
  rw [hinner, hnorm] at h1
  linarith

/-- Conditional second-moment bound on the aggregated gradient (equations (3.19)–(3.20),
`\label{thm52:2}`, lines 441–457): combining $\mathbb{E}_k[\|A_k\|^2] \le E \mathbb{E}_k[\|G_k\|^2]$
with Assumption 3.2 gives
$\mathbb{E}_k[\|A_k\|^2] \le 2 A' (F(w_k) - F_{\mathrm{low}}) + B' \|\nabla F(w_k)\|^2 + C'$
almost everywhere, where $A' = A E$, $B' = B E$, and $C' = C E$. -/
theorem condExp_norm_A_sq_le {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {F_low : ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α E A_sm B_sm C_sm : ℝ}
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm) (k : ℕ) :
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ≤
        2 * (A_sm * E) * (F (w k ω) - F_low) +
          (B_sm * E) * ‖∇ F (w k ω)‖ ^ 2 + C_sm * E := by
  filter_upwards [hres.condExp_norm_sq_le k, hgrad.condExp_norm_sq_le k] with ω hA hG
  have hEmul :
      E * μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω ≤
        E * (2 * A_sm * (F (w k ω) - F_low) + B_sm * ‖∇ F (w k ω)‖ ^ 2 + C_sm) :=
    mul_le_mul_of_nonneg_left hG hres.e_pos.le
  linarith

/-- Expected suboptimality gap $\delta_k := \mathbb{E}[F(w_k) - F_{\mathrm{low}}]$
(Section 3, line 471). -/
def expectedSuboptimality (μ : Measure Ω) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (F_low : ℝ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ∫ ω, (F (w k ω) - F_low) ∂μ

/-- Scaled expected squared gradient norm
$r_k := (1 - \sin(\alpha)) \mathbb{E}[\|\nabla F(w_k)\|^2]$ (Section 3, line 476). -/
def scaledExpectedGradSq (μ : Measure Ω) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ) (k : ℕ) : ℝ :=
  (1 - Real.sin α) * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ

/-- Expected gradient norm $\mathbb{E}[\|\nabla F(w_k)\|]$ (Theorem 3.4, equation (3.14),
line 422). -/
def expectedGradNorm (μ : Measure Ω) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  ∫ ω, ‖∇ F (w k ω)‖ ∂μ

/-- For any $L$-smooth objective bounded below by $F_{\mathrm{low}}$, the expected suboptimality
$\delta_k = \mathbb{E}[F(w_k) - F_{\mathrm{low}}]$ is nonnegative. -/
theorem expectedSuboptimality_nonneg {F : EuclideanSpace ℝ (Fin d) → ℝ} {L F_low : ℝ}
    (hF : IsLSmoothBoundedBelow F L F_low) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ expectedSuboptimality μ F F_low w k :=
  integral_nonneg fun ω ↦ hF.sub_nonneg (w k ω)

/-- For $\alpha \in [0, \pi / 2)$, the scaled expected squared gradient norm
$r_k = (1 - \sin(\alpha)) \mathbb{E}[\|\nabla F(w_k)\|^2]$ is nonnegative. -/
theorem scaledExpectedGradSq_nonneg {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (k : ℕ) :
    0 ≤ scaledExpectedGradSq μ F w α k :=
  mul_nonneg (one_sub_sin_pos hα0 hα).le (integral_nonneg fun ω ↦ sq_nonneg ‖∇ F (w k ω)‖)

/-- The expected gradient norm $\mathbb{E}[\|\nabla F(w_k)\|]$ is nonnegative. -/
theorem expectedGradNorm_nonneg (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    0 ≤ expectedGradNorm μ F w k :=
  integral_nonneg fun ω ↦ norm_nonneg (∇ F (w k ω))

/-- Unconditional Jensen inequality
$\mathbb{E}[\|\nabla F(w_k)\|]^2 \le \mathbb{E}[\|\nabla F(w_k)\|^2]$
(Section 3, line 538). -/
theorem sq_expectedGradNorm_le_integral_norm_grad_sq [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ} {L F_low : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G) (k : ℕ) :
    (expectedGradNorm μ F w k) ^ 2 ≤ ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ := by
  let m := expectedGradNorm μ F w k
  have hint1 : Integrable (fun ω ↦ ‖∇ F (w k ω)‖) μ :=
    hproc.integrable_norm_grad hF.lipschitzGrad k
  have hint2 : Integrable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ :=
    hproc.integrable_norm_grad_sq hF.lipschitzGrad k
  have hint_lhs : Integrable (fun ω ↦ 2 * m * ‖∇ F (w k ω)‖ - m ^ 2) μ :=
    (hint1.const_mul (2 * m)).sub (integrable_const (m ^ 2))
  have hpt : ∀ ω, 2 * m * ‖∇ F (w k ω)‖ - m ^ 2 ≤ ‖∇ F (w k ω)‖ ^ 2 := by
    intro ω
    have hsq : 0 ≤ (‖∇ F (w k ω)‖ - m) ^ 2 := sq_nonneg _
    linarith
  have hmono := integral_mono hint_lhs hint2 hpt
  have hlhs : (∫ ω, (2 * m * ‖∇ F (w k ω)‖ - m ^ 2) ∂μ) = m ^ 2 := by
    rw [integral_sub (hint1.const_mul (2 * m)) (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change 2 * m * m - m ^ 2 = m ^ 2
    ring
  linarith

/-- Scaled unconditional Jensen inequality
$(1 - \sin(\alpha)) \mathbb{E}[\|\nabla F(w_k)\|]^2 \le r_k$ (line 538). -/
theorem one_sub_sin_mul_sq_expectedGradNorm_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ} {L F_low α : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) (k : ℕ) :
    (1 - Real.sin α) * (expectedGradNorm μ F w k) ^ 2 ≤ scaledExpectedGradSq μ F w α k :=
  mul_le_mul_of_nonneg_left (sq_expectedGradNorm_le_integral_norm_grad_sq hF hproc k)
    (one_sub_sin_pos hα0 hα).le

/-- Total expectation lower bound on $\mathbb{E}[\langle \nabla F(w_k), A_k \rangle]$ via the
Tower Property (equation (3.18) `\label{thm52:1}` and lines 465–468):
$(1 - \sin(\alpha)) \mathbb{E}[\|\nabla F(w_k)\|^2] \le
\mathbb{E}[\langle \nabla F(w_k), A_k \rangle]$. -/
theorem scaledExpectedGradSq_le_integral_inner_grad_A [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ} {L F_low α E : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E) (k : ℕ) :
    scaledExpectedGradSq μ F w α k ≤ ∫ ω, ⟪∇ F (w k ω), A k ω⟫ ∂μ := by
  have hae : ∀ᵐ ω ∂μ,
      (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2 ≤
        μ[fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫ | ℱ k] ω := by
    filter_upwards [hres.inner_condExp_ge k,
      hproc.condExp_inner_grad_A hF.lipschitzGrad k] with ω h1 h2
    rw [real_inner_comm] at h1
    exact h1.trans_eq h2.symm
  have hint_lhs : Integrable (fun ω ↦ (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2) μ :=
    (hproc.integrable_norm_grad_sq hF.lipschitzGrad k).const_mul (1 - Real.sin α)
  have hint_rhs : Integrable (μ[fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫ | ℱ k]) μ :=
    integrable_condExp
  calc
    scaledExpectedGradSq μ F w α k
        = ∫ ω, (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2 ∂μ :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ ω, μ[fun ω' ↦ ⟪∇ F (w k ω'), A k ω'⟫ | ℱ k] ω ∂μ :=
      integral_mono_ae hint_lhs hint_rhs hae
    _ = ∫ ω, ⟪∇ F (w k ω), A k ω⟫ ∂μ :=
      integral_condExp (ℱ.le k)

/-- Total expectation upper bound on $\mathbb{E}[\|A_k\|^2]$ via the Tower Property
(equations (3.20) and (3.22), lines 456–468):
$\mathbb{E}[\|A_k\|^2] \le 2 A' \delta_k + B' \mathbb{E}[\|\nabla F(w_k)\|^2] + C'$,
where $A' = A E$, $B' = B E$, and $C' = C E$. -/
theorem integral_norm_A_sq_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm) (k : ℕ) :
    (∫ ω, ‖A k ω‖ ^ 2 ∂μ) ≤
      2 * (A_sm * E) * expectedSuboptimality μ F F_low w k +
        (B_sm * E) * (∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) + C_sm * E := by
  have hae := condExp_norm_A_sq_le hres hgrad k
  have hint_sub : Integrable (fun ω ↦ F (w k ω) - F_low) μ :=
    (hproc.integrable_obj hF.lipschitzGrad hF.bddBelow k).sub (integrable_const F_low)
  have hint_grad : Integrable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ :=
    hproc.integrable_norm_grad_sq hF.lipschitzGrad k
  have hint1 : Integrable (fun ω ↦ 2 * (A_sm * E) * (F (w k ω) - F_low)) μ :=
    hint_sub.const_mul (2 * (A_sm * E))
  have hint2 : Integrable (fun ω ↦ (B_sm * E) * ‖∇ F (w k ω)‖ ^ 2) μ :=
    hint_grad.const_mul (B_sm * E)
  have hint12 :
      Integrable (fun ω ↦
        2 * (A_sm * E) * (F (w k ω) - F_low) + (B_sm * E) * ‖∇ F (w k ω)‖ ^ 2) μ :=
    hint1.add hint2
  have hint3 : Integrable (fun _ : Ω ↦ C_sm * E) μ := integrable_const (C_sm * E)
  have hint_rhs :
      Integrable (fun ω ↦
        2 * (A_sm * E) * (F (w k ω) - F_low) +
          (B_sm * E) * ‖∇ F (w k ω)‖ ^ 2 + C_sm * E) μ :=
    hint12.add hint3
  calc
    (∫ ω, ‖A k ω‖ ^ 2 ∂μ)
        = ∫ ω, μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ∂μ :=
      (integral_condExp (ℱ.le k)).symm
    _ ≤ ∫ ω,
          (2 * (A_sm * E) * (F (w k ω) - F_low) +
            (B_sm * E) * ‖∇ F (w k ω)‖ ^ 2 + C_sm * E) ∂μ :=
      integral_mono_ae integrable_condExp hint_rhs hae
    _ = (∫ ω, (2 * (A_sm * E) * (F (w k ω) - F_low) +
          (B_sm * E) * ‖∇ F (w k ω)‖ ^ 2) ∂μ) +
          ∫ _ : Ω, C_sm * E ∂μ :=
      integral_add hint12 hint3
    _ = (∫ ω, 2 * (A_sm * E) * (F (w k ω) - F_low) ∂μ) +
          (∫ ω, (B_sm * E) * ‖∇ F (w k ω)‖ ^ 2 ∂μ) +
          ∫ _ : Ω, C_sm * E ∂μ := by
      rw [integral_add hint1 hint2]
    _ = 2 * (A_sm * E) * expectedSuboptimality μ F F_low w k +
          (B_sm * E) * (∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) + C_sm * E := by
      rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
      rfl

/-- **Equation (3.22)** (`\label{thm52:11}`, lines 466–469): taking total expectations and using
the Tower Property yields
$\delta_{k+1} \le (1 + L \alpha_k^2 A') \delta_k -
\left(\alpha_k (1 - \sin(\alpha)) - \frac{L \alpha_k^2 B'}{2}\right)
\mathbb{E}[\|\nabla F(w_k)\|^2] + \frac{L \alpha_k^2 C'}{2}$,
where $A' = A E$, $B' = B E$, and $C' = C E$. -/
theorem expectedSuboptimality_succ_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (k : ℕ) :
    expectedSuboptimality μ F F_low w (k + 1) ≤
      (1 + L * (step k) ^ 2 * (A_sm * E)) * expectedSuboptimality μ F F_low w k -
        (step k * (1 - Real.sin α) - L * (step k) ^ 2 * (B_sm * E) / 2) *
          (∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) +
        L * (step k) ^ 2 * (C_sm * E) / 2 := by
  have hint_sub : ∀ j, Integrable (fun ω ↦ F (w j ω) - F_low) μ :=
    fun j ↦ (hproc.integrable_obj hF.lipschitzGrad hF.bddBelow j).sub (integrable_const F_low)
  have hint_inner : Integrable (fun ω ↦ ⟪∇ F (w k ω), A k ω⟫) μ :=
    hproc.integrable_inner_grad_A hF.lipschitzGrad k
  have hint_Asq : Integrable (fun ω ↦ ‖A k ω‖ ^ 2) μ :=
    hproc.integrable_sq_A k
  have hpt : ∀ ω,
      F (w (k + 1) ω) - F_low ≤
        (F (w k ω) - F_low) - step k * ⟪∇ F (w k ω), A k ω⟫ +
          L * (step k) ^ 2 / 2 * ‖A k ω‖ ^ 2 := by
    intro ω
    have h := obj_succ_le hF hproc k ω
    linarith
  have hint_diff :
      Integrable (fun ω ↦ (F (w k ω) - F_low) - step k * ⟪∇ F (w k ω), A k ω⟫) μ :=
    (hint_sub k).sub (hint_inner.const_mul (step k))
  have hint_quad :
      Integrable (fun ω ↦ L * (step k) ^ 2 / 2 * ‖A k ω‖ ^ 2) μ :=
    hint_Asq.const_mul (L * (step k) ^ 2 / 2)
  have hint_rhs :
      Integrable (fun ω ↦
        (F (w k ω) - F_low) - step k * ⟪∇ F (w k ω), A k ω⟫ +
          L * (step k) ^ 2 / 2 * ‖A k ω‖ ^ 2) μ :=
    hint_diff.add hint_quad
  have hint_step :
      expectedSuboptimality μ F F_low w (k + 1) ≤
        expectedSuboptimality μ F F_low w k -
          step k * (∫ ω, ⟪∇ F (w k ω), A k ω⟫ ∂μ) +
          L * (step k) ^ 2 / 2 * (∫ ω, ‖A k ω‖ ^ 2 ∂μ) := by
    calc
      expectedSuboptimality μ F F_low w (k + 1)
          ≤ ∫ ω, ((F (w k ω) - F_low) - step k * ⟪∇ F (w k ω), A k ω⟫ +
              L * (step k) ^ 2 / 2 * ‖A k ω‖ ^ 2) ∂μ :=
        integral_mono (hint_sub (k + 1)) hint_rhs hpt
      _ = (∫ ω, ((F (w k ω) - F_low) - step k * ⟪∇ F (w k ω), A k ω⟫) ∂μ) +
            ∫ ω, L * (step k) ^ 2 / 2 * ‖A k ω‖ ^ 2 ∂μ :=
        integral_add hint_diff hint_quad
      _ = expectedSuboptimality μ F F_low w k -
            (∫ ω, step k * ⟪∇ F (w k ω), A k ω⟫ ∂μ) +
            ∫ ω, L * (step k) ^ 2 / 2 * ‖A k ω‖ ^ 2 ∂μ := by
        rw [integral_sub (hint_sub k) (hint_inner.const_mul (step k))]
        rfl
      _ = expectedSuboptimality μ F F_low w k -
            step k * (∫ ω, ⟪∇ F (w k ω), A k ω⟫ ∂μ) +
            L * (step k) ^ 2 / 2 * (∫ ω, ‖A k ω‖ ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_const_mul]
  have hinner_ge := scaledExpectedGradSq_le_integral_inner_grad_A hF hproc hres k
  have hAsq_le := integral_norm_A_sq_le hF hproc hres hgrad k
  have hL_nonneg : 0 ≤ L := hF.nonneg_L
  have hstep_nonneg : 0 ≤ step k := (hproc.step_pos k).le
  have hLstep_nonneg : 0 ≤ L * (step k) ^ 2 / 2 := by positivity
  have hmul_inner :
      step k * scaledExpectedGradSq μ F w α k ≤ step k * ∫ ω, ⟪∇ F (w k ω), A k ω⟫ ∂μ :=
    mul_le_mul_of_nonneg_left hinner_ge hstep_nonneg
  have hmul_Asq :
      L * (step k) ^ 2 / 2 * (∫ ω, ‖A k ω‖ ^ 2 ∂μ) ≤
        L * (step k) ^ 2 / 2 *
          (2 * (A_sm * E) * expectedSuboptimality μ F F_low w k +
            (B_sm * E) * (∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) + C_sm * E) :=
    mul_le_mul_of_nonneg_left hAsq_le hLstep_nonneg
  unfold scaledExpectedGradSq at hmul_inner
  linarith

/-- Step-size condition consequence (Section 3, line 476): if $\{\alpha_k\}$ is positive and
non-increasing with $\alpha_0 \le \frac{1 - \sin(\alpha)}{L B'}$ and $L, B' \ge 0$, then
$L B' \alpha_k \le 1 - \sin(\alpha)$ for all $k \in \mathbb{N}$. -/
private theorem mul_step_le_one_sub_sin {L B' α : ℝ} {step : ℕ → ℝ}
    (hL : 0 ≤ L) (hB' : 0 ≤ B') (hstep_pos : ∀ k, 0 < step k)
    (hanti : Antitone step) (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * B')) (k : ℕ) :
    L * B' * step k ≤ 1 - Real.sin α := by
  have hLB_nonneg : 0 ≤ L * B' := mul_nonneg hL hB'
  have hLB_ne : L * B' ≠ 0 := by
    intro hzero
    have h0 : step 0 ≤ 0 := by
      simpa [hzero] using hstep0
    exact (hstep_pos 0).not_ge h0
  have hLB_pos : 0 < L * B' := lt_of_le_of_ne hLB_nonneg hLB_ne.symm
  have h0 : step 0 * (L * B') ≤ 1 - Real.sin α := (le_div_iff₀ hLB_pos).1 hstep0
  have hk : step k ≤ step 0 := hanti (Nat.zero_le k)
  calc
    L * B' * step k = step k * (L * B') := by ring
    _ ≤ step 0 * (L * B') := mul_le_mul_of_nonneg_right hk hLB_nonneg
    _ ≤ 1 - Real.sin α := h0

/-- **Equations (3.23)–(3.24)** (Section 3, lines 473–479): under the learning rate condition
$\alpha_0 \le \frac{1 - \sin(\alpha)}{L B'}$ ($B' = B E$), for every $k \in \mathbb{N}$,
$\frac{\alpha_k}{2} r_k \le (1 + \alpha_k^2 L A') \delta_k - \delta_{k+1} +
\frac{L C' \alpha_k^2}{2}$. -/
theorem half_step_mul_scaledExpectedGradSq_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {L F_low α E A_sm B_sm C_sm : ℝ}
    {step : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsLSmoothBoundedBelow F L F_low) (hproc : IsAdaptedBrsgd ℱ μ step w A G)
    (hres : IsWeakByzantineResilient ℱ μ F w A G α E)
    (hgrad : HasExpectedSmoothGrad ℱ μ F F_low w G A_sm B_sm C_sm)
    (hanti : Antitone step)
    (hstep0 : step 0 ≤ (1 - Real.sin α) / (L * (B_sm * E))) (k : ℕ) :
    step k / 2 * scaledExpectedGradSq μ F w α k ≤
      (1 + (step k) ^ 2 * L * (A_sm * E)) * expectedSuboptimality μ F F_low w k -
        expectedSuboptimality μ F F_low w (k + 1) +
        L * (C_sm * E) * (step k) ^ 2 / 2 := by
  have hdesc := expectedSuboptimality_succ_le hF hproc hres hgrad k
  have hLB_le : L * (B_sm * E) * step k ≤ 1 - Real.sin α :=
    mul_step_le_one_sub_sin hF.nonneg_L (mul_nonneg hgrad.b_nonneg hres.e_pos.le)
      hproc.step_pos hanti hstep0 k
  have hgrad_nonneg : 0 ≤ ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg ‖∇ F (w k ω)‖
  have hcoeff :
      step k / 2 * (1 - Real.sin α) ≤
        step k * (1 - Real.sin α) - L * (step k) ^ 2 * (B_sm * E) / 2 := by
    have hmul : step k * (L * (B_sm * E) * step k) ≤ step k * (1 - Real.sin α) :=
      mul_le_mul_of_nonneg_left hLB_le (hproc.step_pos k).le
    linarith
  have hterm :
      step k / 2 * scaledExpectedGradSq μ F w α k ≤
        (step k * (1 - Real.sin α) - L * (step k) ^ 2 * (B_sm * E) / 2) *
          (∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) := by
    unfold scaledExpectedGradSq
    calc
      step k / 2 * ((1 - Real.sin α) * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ)
          = (step k / 2 * (1 - Real.sin α)) * ∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ := by ring
      _ ≤ (step k * (1 - Real.sin α) - L * (step k) ^ 2 * (B_sm * E) / 2) *
            (∫ ω, ‖∇ F (w k ω)‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_right hcoeff hgrad_nonneg
  linarith

end DescentRecurrence

/-! ### Product and summation bounds (equations (3.26)–(3.35)) -/

section ProductAndSumBounds

/-- For $x \ge 0$, $\log(1 + x) \le x$ (Section 3, line 513). -/
theorem log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    Real.log (1 + x) ≤ Real.log (Real.exp x) := Real.log_le_log hpos hexp
    _ = x := Real.log_exp x

/-- Finite log-sum upper bound (equation (3.31) `\label{eq_tmp_ref}`, line 515):
for $L, A' \ge 0$,
$\sum_{k=0}^{K-1} \log(1 + L A' \alpha_k^2) \le L A' \sum_{k=0}^{K-1} \alpha_k^2$. -/
theorem sum_log_one_add_le {L A' : ℝ} (hL : 0 ≤ L) (hA' : 0 ≤ A')
    (step : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, Real.log (1 + L * A' * (step k) ^ 2) ≤
      L * A' * ∑ k ∈ Finset.range K, (step k) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnonneg : 0 ≤ L * A' * (step k) ^ 2 := by positivity
  exact log_one_add_le_self hnonneg

/-- Infinite log-series bound (equation (3.31) `\label{eq_tmp_ref}`, line 515):
if $\sum_{k=0}^\infty \alpha_k^2 < \infty$ and $L, A' \ge 0$, then
$\sum_{k=0}^\infty \log(1 + L A' \alpha_k^2)$ is summable and bounded above by
$L A' \sum_{k=0}^\infty \alpha_k^2$. -/
theorem tsum_log_one_add_le {L A' : ℝ} {step : ℕ → ℝ}
    (hL : 0 ≤ L) (hA' : 0 ≤ A') (hsum : Summable (fun k ↦ (step k) ^ 2)) :
    Summable (fun k ↦ Real.log (1 + L * A' * (step k) ^ 2)) ∧
      (∑' k, Real.log (1 + L * A' * (step k) ^ 2)) ≤ L * A' * ∑' k, (step k) ^ 2 := by
  have hnonneg : ∀ k, 0 ≤ Real.log (1 + L * A' * (step k) ^ 2) := by
    intro k
    refine Real.log_nonneg ?_
    have : 0 ≤ L * A' * (step k) ^ 2 := by positivity
    linarith
  have hle : ∀ k, Real.log (1 + L * A' * (step k) ^ 2) ≤ L * A' * (step k) ^ 2 := by
    intro k
    have : 0 ≤ L * A' * (step k) ^ 2 := by positivity
    exact log_one_add_le_self this
  have hsum_scaled : Summable (fun k ↦ L * A' * (step k) ^ 2) :=
    hsum.mul_left (L * A')
  have hsum_log : Summable (fun k ↦ Real.log (1 + L * A' * (step k) ^ 2)) :=
    Summable.of_nonneg_of_le hnonneg hle hsum_scaled
  refine ⟨hsum_log, ?_⟩
  calc
    (∑' k, Real.log (1 + L * A' * (step k) ^ 2))
        ≤ ∑' k, L * A' * (step k) ^ 2 := hsum_log.tsum_le_tsum hle hsum_scaled
    _ = L * A' * ∑' k, (step k) ^ 2 := tsum_mul_left

/-- Finite product exponential upper bound (Section 3, lines 514–517, and Section 4,
line 629): for $L, A' \ge 0$,
$\prod_{k=0}^{K-1} (1 + L A' \alpha_k^2) \le \exp\left(L A' \sum_{k=0}^{K-1} \alpha_k^2\right)$. -/
theorem prod_one_add_le_exp_sum {L A' : ℝ} (hL : 0 ≤ L) (hA' : 0 ≤ A')
    (step : ℕ → ℝ) (K : ℕ) :
    ∏ k ∈ Finset.range K, (1 + L * A' * (step k) ^ 2) ≤
      Real.exp (L * A' * ∑ k ∈ Finset.range K, (step k) ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_add (L * A'), Real.exp_add]
    have hpos : 0 ≤ 1 + L * A' * (step K) ^ 2 := (one_add_mul_sq_pos hL hA').le
    have hexp : 1 + L * A' * (step K) ^ 2 ≤ Real.exp (L * A' * (step K) ^ 2) := by
      linarith [Real.add_one_le_exp (L * A' * (step K) ^ 2)]
    exact mul_le_mul ih hexp hpos (Real.exp_pos _).le

/-- Uniform product bound by the infinite series $Q = \sum_{k=0}^\infty \alpha_k^2$
(Section 3, lines 515–517):
$\prod_{k=0}^{K-1} (1 + L A' \alpha_k^2) \le \exp\left(L A' \sum_{k=0}^\infty \alpha_k^2\right)$. -/
theorem prod_one_add_le_exp_tsum {L A' : ℝ} {step : ℕ → ℝ}
    (hL : 0 ≤ L) (hA' : 0 ≤ A') (hsum : Summable (fun k ↦ (step k) ^ 2)) (K : ℕ) :
    ∏ k ∈ Finset.range K, (1 + L * A' * (step k) ^ 2) ≤
      Real.exp (L * A' * ∑' k, (step k) ^ 2) := by
  refine (prod_one_add_le_exp_sum hL hA' step K).trans ?_
  refine Real.exp_le_exp.2 ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL hA')
  exact hsum.sum_le_tsum (Finset.range K) fun k _ ↦ sq_nonneg (step k)

/-- **Equation (3.32)** (`\label{eq_tmp2}`, line 519): for $L, A' \ge 0$ and all $n \in \mathbb{N}$,
$\prod_{j=0}^{n-1} \frac{1}{1 + L A' \alpha_j^2} \le 1$. -/
theorem prod_inv_one_add_le_one {L A' : ℝ} (hL : 0 ≤ L) (hA' : 0 ≤ A')
    (step : ℕ → ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + L * A' * (step j) ^ 2)⁻¹ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hpos : 0 ≤ (1 + L * A' * (step n) ^ 2)⁻¹ :=
      inv_nonneg.2 (one_add_mul_sq_pos hL hA').le
    have hle1 : (1 + L * A' * (step n) ^ 2)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have : 0 ≤ L * A' * (step n) ^ 2 := by positivity
      linarith
    simpa only [mul_one] using mul_le_mul ih hle1 hpos zero_le_one

/-- Pointwise bound $W_k \le \frac{\alpha_k}{\alpha_{-1}}$ and
$\alpha_k W_k \le \frac{\alpha_k^2}{\alpha_{-1}}$ when $L, A' \ge 0$ and $\alpha_k, \alpha_{-1} > 0$
(equations (3.27) and (3.32)–(3.33), lines 497 and 519–524). -/
theorem mul_weightingSeq_le_sq_div {L A' a_neg1 : ℝ} {step : ℕ → ℝ}
    (hL : 0 ≤ L) (hA' : 0 ≤ A') (ha_neg1 : 0 < a_neg1) (hstep_pos : ∀ k, 0 < step k) (k : ℕ) :
    step k * weightingSeq L A' a_neg1 step k ≤ (step k) ^ 2 / a_neg1 := by
  rw [weightingSeq_eq_div_mul_prod ha_neg1.ne' (fun j ↦ (hstep_pos j).ne') k]
  have hprod_le : ∏ j ∈ Finset.range (k + 1), (1 + L * A' * (step j) ^ 2)⁻¹ ≤ 1 :=
    prod_inv_one_add_le_one hL hA' step (k + 1)
  have hcoeff_nonneg : 0 ≤ (step k) ^ 2 / a_neg1 := div_nonneg (sq_nonneg (step k)) ha_neg1.le
  calc
    step k * (step k / a_neg1 * ∏ j ∈ Finset.range (k + 1), (1 + L * A' * (step j) ^ 2)⁻¹)
        = ((step k) ^ 2 / a_neg1) *
            ∏ j ∈ Finset.range (k + 1), (1 + L * A' * (step j) ^ 2)⁻¹ := by ring
    _ ≤ ((step k) ^ 2 / a_neg1) * 1 := mul_le_mul_of_nonneg_left hprod_le hcoeff_nonneg
    _ = (step k) ^ 2 / a_neg1 := mul_one _

/-- Partial sum bound
$\sum_{k=0}^{K-1} \alpha_k W_k \le \frac{1}{\alpha_{-1}} \sum_{k=0}^{K-1} \alpha_k^2$
(equation (3.33), line 523, and Section 4, line 622). -/
theorem sum_mul_weightingSeq_le_sum_sq_div {L A' a_neg1 : ℝ} {step : ℕ → ℝ}
    (hL : 0 ≤ L) (hA' : 0 ≤ A') (ha_neg1 : 0 < a_neg1) (hstep_pos : ∀ k, 0 < step k) (K : ℕ) :
    ∑ k ∈ Finset.range K, step k * weightingSeq L A' a_neg1 step k ≤
      (∑ k ∈ Finset.range K, (step k) ^ 2) / a_neg1 := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun k _ ↦ mul_weightingSeq_le_sq_div hL hA' ha_neg1 hstep_pos k

/-- Reciprocal formula for $W_{K-1}$ when $a_{-1} = \alpha_0$ and $K \ge 1$ (equation (3.28),
`\label{eq_tmp1}`, lines 501–503):
$\frac{1}{K W_{K-1}} = \frac{\alpha_0}{K \alpha_{K-1}} \prod_{k=0}^{K-1} (1 + L A' \alpha_k^2)$. -/
theorem inv_mul_weightingSeq_sub_one {L A' : ℝ} {step : ℕ → ℝ}
    (hstep_pos : ∀ k, 0 < step k) {K : ℕ} (hK : 0 < K) :
    ((K : ℝ) * weightingSeq L A' (step 0) step (K - 1))⁻¹ =
      step 0 / ((K : ℝ) * step (K - 1)) *
        ∏ k ∈ Finset.range K, (1 + L * A' * (step k) ^ 2) := by
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel hK
  rw [weightingSeq_eq_div_mul_prod (hstep_pos 0).ne' (fun j ↦ (hstep_pos j).ne') (K - 1), hK1]
  rw [mul_inv, mul_inv, inv_div, ← Finset.prod_inv_distrib]
  simp only [inv_inv]
  ring

/-- Deterministic finite-$K$ product bound from Lemma 3.3 and equations (3.28)–(3.33)
(`\label{eq_tmp1}`, `\label{eq_tmp2}`, and Section 4 equations (4.4)–(4.6), lines 501–524
and 622–631): for any sequences $\{r_k\}, \{d_k\}, \{a_k\}$ satisfying the hypotheses of Lemma 3.3
with $a_{-1} = a_0$, and for every $K \ge 1$,
$\min_{0 \le k \le K-1} r_k \le \frac{\exp(L A' Q_K)}{K a_{K-1}} (2 d_0 + L C' Q_K)$,
where $Q_K = \sum_{k=0}^{K-1} a_k^2$. -/
theorem inf'_le_exp_sum_sq_mul_of_recurrence {L A' C' : ℝ} {r d a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA' : 0 ≤ A') (hC' : 0 ≤ C')
    (ha : ∀ k, 0 < a k) (hanti : Antitone a) (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k : ℕ,
      a k / 2 * r k ≤ (1 + (a k) ^ 2 * L * A') * d k - d (k + 1) + L * C' * (a k) ^ 2 / 2)
    {K : ℕ} (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.2 hK.ne') r ≤
      Real.exp (L * A' * ∑ k ∈ Finset.range K, (a k) ^ 2) *
        (2 * d 0 + L * C' * ∑ k ∈ Finset.range K, (a k) ^ 2) /
        ((K : ℝ) * a (K - 1)) := by
  have hlem := lem_weighting_sequence hL hA' hC' (ha 0) ha le_rfl hanti hd hrec hK
  let W := weightingSeq L A' (a 0) a
  let Q_K := ∑ k ∈ Finset.range K, (a k) ^ 2
  let P_K := ∏ k ∈ Finset.range K, (1 + L * A' * (a k) ^ 2)
  have hKW_pos : 0 < (K : ℝ) * W (K - 1) :=
    mul_pos (Nat.cast_pos.2 hK) (weightingSeq_pos hL hA' (ha 0) ha (K - 1))
  have hsum_aW : ∑ k ∈ Finset.range K, a k * W k ≤ Q_K / a 0 :=
    sum_mul_weightingSeq_le_sum_sq_div hL hA' (ha 0) ha K
  have hinv : ((K : ℝ) * W (K - 1))⁻¹ = a 0 / ((K : ℝ) * a (K - 1)) * P_K :=
    inv_mul_weightingSeq_sub_one ha hK
  have hP_le : P_K ≤ Real.exp (L * A' * Q_K) := prod_one_add_le_exp_sum hL hA' a K
  have hQK_nonneg : 0 ≤ Q_K := Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)
  have hK_a_pos : 0 < (K : ℝ) * a (K - 1) := mul_pos (Nat.cast_pos.2 hK) (ha (K - 1))
  have ha0_ne : a 0 ≠ 0 := (ha 0).ne'
  have hstep1 :
      2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * ∑ k ∈ Finset.range K, a k * W k ≤
        2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * (Q_K / a 0) := by
    have hcoeff_nonneg : 0 ≤ L * C' / ((K : ℝ) * W (K - 1)) :=
      div_nonneg (mul_nonneg hL hC') hKW_pos.le
    linarith [mul_le_mul_of_nonneg_left hsum_aW hcoeff_nonneg]
  have hstep2 :
      2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * (Q_K / a 0) =
        P_K * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) := by
    calc
      2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * (Q_K / a 0)
          = ((2 * d 0 + L * C' * Q_K) / a 0) * ((K : ℝ) * W (K - 1))⁻¹ := by ring
      _ = ((2 * d 0 + L * C' * Q_K) / a 0) * (a 0 / ((K : ℝ) * a (K - 1)) * P_K) := by
        rw [hinv]
      _ = P_K * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) := by
        field_simp [ha0_ne]
  have hstep3 :
      P_K * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) ≤
        Real.exp (L * A' * Q_K) * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) := by
    refine div_le_div_of_nonneg_right ?_ hK_a_pos.le
    have h2d_nonneg : 0 ≤ 2 * d 0 + L * C' * Q_K := by
      have : 0 ≤ 2 * d 0 := mul_nonneg zero_le_two (hd 0)
      have : 0 ≤ L * C' * Q_K := mul_nonneg (mul_nonneg hL hC') hQK_nonneg
      linarith
    exact mul_le_mul_of_nonneg_right hP_le h2d_nonneg
  exact (hlem.trans (hstep1.trans_eq hstep2)).trans hstep3

/-- Random-iterate finite-$K$ product bound from Lemma 3.5 and equations (3.28)–(3.33)
(Section 3.1, lines 585–590, and Remark 4.2, line 643): under the same assumptions as
`inf'_le_exp_sum_sq_mul_of_recurrence`, for every $K \ge 1$,
$\mathbb{E}[r_{R_K}] \le \frac{\exp(L A' Q_K)}{K a_{K-1}} (2 d_0 + L C' Q_K)$. -/
theorem expectedSelectedIterate_le_exp_sum_sq_mul_of_recurrence {L A' C' : ℝ} {r d a : ℕ → ℝ}
    (hL : 0 ≤ L) (hA' : 0 ≤ A') (hC' : 0 ≤ C')
    (ha : ∀ k, 0 < a k) (hanti : Antitone a) (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k : ℕ,
      a k / 2 * r k ≤ (1 + (a k) ^ 2 * L * A') * d k - d (k + 1) + L * C' * (a k) ^ 2 / 2)
    {K : ℕ} (hK : 0 < K) :
    expectedSelectedIterate L A' (a 0) a K r ≤
      Real.exp (L * A' * ∑ k ∈ Finset.range K, (a k) ^ 2) *
        (2 * d 0 + L * C' * ∑ k ∈ Finset.range K, (a k) ^ 2) /
        ((K : ℝ) * a (K - 1)) := by
  have hlem := lem_weighting_sequence_random hL hA' hC' (ha 0) ha le_rfl hanti hd hrec hK
  let W := weightingSeq L A' (a 0) a
  let Q_K := ∑ k ∈ Finset.range K, (a k) ^ 2
  let P_K := ∏ k ∈ Finset.range K, (1 + L * A' * (a k) ^ 2)
  have hKW_pos : 0 < (K : ℝ) * W (K - 1) :=
    mul_pos (Nat.cast_pos.2 hK) (weightingSeq_pos hL hA' (ha 0) ha (K - 1))
  have hsum_aW : ∑ k ∈ Finset.range K, a k * W k ≤ Q_K / a 0 :=
    sum_mul_weightingSeq_le_sum_sq_div hL hA' (ha 0) ha K
  have hinv : ((K : ℝ) * W (K - 1))⁻¹ = a 0 / ((K : ℝ) * a (K - 1)) * P_K :=
    inv_mul_weightingSeq_sub_one ha hK
  have hP_le : P_K ≤ Real.exp (L * A' * Q_K) := prod_one_add_le_exp_sum hL hA' a K
  have hQK_nonneg : 0 ≤ Q_K := Finset.sum_nonneg fun k _ ↦ sq_nonneg (a k)
  have hK_a_pos : 0 < (K : ℝ) * a (K - 1) := mul_pos (Nat.cast_pos.2 hK) (ha (K - 1))
  have ha0_ne : a 0 ≠ 0 := (ha 0).ne'
  have hstep1 :
      2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * ∑ k ∈ Finset.range K, a k * W k ≤
        2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * (Q_K / a 0) := by
    have hcoeff_nonneg : 0 ≤ L * C' / ((K : ℝ) * W (K - 1)) :=
      div_nonneg (mul_nonneg hL hC') hKW_pos.le
    linarith [mul_le_mul_of_nonneg_left hsum_aW hcoeff_nonneg]
  have hstep2 :
      2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * (Q_K / a 0) =
        P_K * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) := by
    calc
      2 * d 0 / (a 0 * (K : ℝ) * W (K - 1)) +
          L * C' / ((K : ℝ) * W (K - 1)) * (Q_K / a 0)
          = ((2 * d 0 + L * C' * Q_K) / a 0) * ((K : ℝ) * W (K - 1))⁻¹ := by ring
      _ = ((2 * d 0 + L * C' * Q_K) / a 0) * (a 0 / ((K : ℝ) * a (K - 1)) * P_K) := by
        rw [hinv]
      _ = P_K * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) := by
        field_simp [ha0_ne]
  have hstep3 :
      P_K * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) ≤
        Real.exp (L * A' * Q_K) * (2 * d 0 + L * C' * Q_K) / ((K : ℝ) * a (K - 1)) := by
    refine div_le_div_of_nonneg_right ?_ hK_a_pos.le
    have h2d_nonneg : 0 ≤ 2 * d 0 + L * C' * Q_K := by
      have : 0 ≤ 2 * d 0 := mul_nonneg zero_le_two (hd 0)
      have : 0 ≤ L * C' * Q_K := mul_nonneg (mul_nonneg hL hC') hQK_nonneg
      linarith
    exact mul_le_mul_of_nonneg_right hP_le h2d_nonneg
  exact (hlem.trans (hstep1.trans_eq hstep2)).trans hstep3

end ProductAndSumBounds

end Papers.arxiv_2208_11879
